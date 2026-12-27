-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.TwiceSky075
set_option linter.all false
set_option Elab.async false

namespace Twice
set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzProjectReduction -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
open Sheet
namespace Shared
variable {H : Law} {f : Decoders}
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {P : Panel} {q : I → ℕ} {z y : K} {E : ℕ}
theorem piece_tall (ho : Output B V F g f w t) (h : Input r g t B V F a w)
    (hΓ : Γ ⊆ t) (hg : GridData (frame r B V F w) (raw f) Γ)
    (hp : Solves (raw f) Γ P) (hi : Irreducible P)
    (hu : jdeg P ≤ 4) (hv : degreeOf 1 P = 1)
    (he : degreeOf 3 P + 4 ≤ E) (hE : 2130706434 ≤ E)
    (hh : Irreducible H) (hvH : degreeOf 1 H = 1)
    (hw : 0 < degreeOf 3 H) (huH : jetDegree H ≤ 4)
    (ha : degreeOf 2 H ≤ 450000) (hs : seedDegree H ≤ E)
    (hc : Counts g Γ H) (hl : Tall h E) :
    Γ.card ≤ 342472*E := by
  by_cases hb : degreeOf 0 (slope P) ≤ 2
  · refine quartic_piece ho h hΓ hg hp hi hu hv hb he hE (by decide) ?_
    intro _ _ _ _ _ _ _ _ _ _ _ _ hn
    omega
  have hud := slope_deg P
  have hu' : jdeg P = 4 := by omega
  have hb' : degreeOf 0 (slope P) = 3 := by omega
  by_cases htall : degreeOf 3 P < 1000000000
  · exact (short_price h ho hΓ hh hvH hw huH ha hs hE hc hi.ne_zero hv.le hu htall hp).trans
      (Nat.mul_le_mul_right E (by decide))
  by_cases ht : ∀ a b c, Pressure.triangle P a b c = 0
  · rcases center_or_small hg hu hb' he hE ht with hsmall|hcenter
    · omega
    obtain ⟨C⟩ := hcenter
    obtain ⟨q,hq,hq'⟩ := exists_profile₄ (frame r B V F w) hi hu hv
    rcases lt_or_ge (d₀+3*(Pressure.ht P-4*d₀))
        (cnt q 3+cnt q 5+cnt q 4+cnt q 4) with hlim|hlim
    · exact center_tall h hE hl ho hΓ hg hp hi hu' hv hb' he (le_of_not_gt htall) hq hq' C hlim
    · exact hg.ordered hi hu' hv hb' he hE hp hq hq' hlim
  · push Not at ht
    obtain ⟨a,b,c,ht⟩ := ht
    exact hg.nonaffine hi hu' hv hb' he hE hp ht
theorem grid_tall (ho : Output B V F g f w t) (h : Input r g t B V F a w)
    (hΓ : Γ ⊆ t) (hg : GridData (frame r B V F w) (raw f) Γ)
    (hf : Solves (raw f) Γ P) (hn : P ≠ 0)
    (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (he : degreeOf 3 P + 4 ≤ E) (hE : 2130706434 ≤ E)
    (hh : Irreducible H) (hvH : degreeOf 1 H = 1)
    (hw : 0 < degreeOf 3 H) (huH : jetDegree H ≤ 4)
    (ha : degreeOf 2 H ≤ 450000) (hs : seedDegree H ≤ E)
    (hc : Counts g Γ H) (hl : Tall h E) :
    Γ.card ≤ (342472+28)*E := by
  rw [Nat.add_mul]
  by_cases hz : degreeOf 1 P = 0
  · have hm : degreeOf 3 P ≤ E := by omega
    have hc := hg.values (Subset.refl _) hn hz ((degree0 P).trans hu) hm
      (by decide) (by decide) hf
    omega
  obtain ⟨Q,⟨R,rfl⟩,hi,hQ⟩ := find_slope (show degreeOf 1 P = 1 by omega)
  have hR := right_ne_zero_of_mul hn
  have hj : jdeg Q + jdeg R ≤ 4 := by
    rw [← show jdeg (Q*R) = jdeg Q + jdeg R from weightedTotalDegree_mul _ Q R hi.ne_zero hR]
    exact hu
  rw [degreeOf_mul_eq hi.ne_zero hR] at he hv
  have hzR : degreeOf 1 R = 0 := by omega
  let Δ := Γ.filter fun z => sample (raw f z) (label z) Q = 0
  let Ω := Γ.filter fun z => ¬sample (raw f z) (label z) Q = 0
  have hΔ : Δ ⊆ Γ := filter_subset ..
  have hΩ : Ω ⊆ Γ := filter_subset ..
  have hΔ' : Solves (raw f) Δ Q := fun _ hz => (mem_filter.mp hz).2
  have hΩ' : Solves (raw f) Ω R := by
    intro z hz
    have hs := hf z (hΩ hz)
    rw [map_mul] at hs
    exact (mul_eq_zero.mp hs).resolve_left (mem_filter.mp hz).2
  have hr := hg.values hΩ hR hzR ((degree0 R).trans (show jdeg R ≤ 4 by omega))
    (show degreeOf 3 R ≤ E by omega) (by decide) (by decide) hΩ'
  have hsize : Δ.card + Ω.card = Γ.card := card_filter_add_card_filter_not _
  have hprice := piece_tall ho h (hΔ.trans hΓ) (hg.mono hΔ) hΔ' hi (by omega) hQ
    (by omega) hE hh hvH hw huH ha hs (fun z hz => hc z (hΔ hz)) hl
  omega
end Shared
end Axis
end Pressure
end Quartz71
end
end

/- QuartzProjectDirect -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Sheet
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {H : Law} {E : ℕ}
theorem tall_bound (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    (hE : 2130706434 ≤ E) (hn : Irreducible H)
    (hx : jetDegree H ≤ 4) (hv : degreeOf 1 H = 1)
    (hw : 0 < degreeOf 3 H) (ha : degreeOf 2 H ≤ 450000)
    (he : seedDegree H + 9 ≤ E) (hc : Counts g Γ H) (hl : Axis.Shared.Tall h E) :
    Γ.card ≤ 342500*E := by
  obtain ⟨f,hf⟩ := output_exists h
  have ht := bank_transfer h hf
  have hs : degreeOf 0 (pderiv 1 H) ≤ 3 := by
    have := slope_degree H
    omega
  obtain ⟨P,hp,hu,hv',hb,hz,hP⟩ := raw_quartic hn.ne_zero
    (ha.trans_lt (by decide)) hx hv.le hs le_rfl hc
  obtain ⟨Q,hq,hj,hl',_,hd,hQ⟩ :=
    ht.shift₄ hΓ hp hv' hu hb (show degreeOf 3 P+9 ≤ E by omega) hP
  have hg : GridData (frame r B V F w) (raw f) t :=
    ⟨(algebraMap K L).injective.comp P1.node.injective,fun _ hz => hf.degree h hz,
      fun _ hz => hf.hits h hz,ht.valuePrices h⟩
  exact Axis.Shared.grid_tall hf h hΓ (hg.mono hΓ) hQ hq hj hl' hd hE hn hv hw hx ha
    (by omega) hc hl
end Pressure
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {H : Law} {b : ℕ}
theorem Input.quartic_of_tall (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    (hn : Irreducible H) (hx : jetDegree H ≤ 4) (hv : degreeOf 1 H = 1)
    (hw : 0 < degreeOf 3 H) (ha : degreeOf 2 H ≤ 450000) (hb : degreeOf 3 H ≤ b)
    (hc : Counts g Γ H)
    (hl : Pressure.Axis.Shared.Tall h (p*b+(degreeOf 2 H+100))) :
    Γ.card ≤ 342500*(p*b+(degreeOf 2 H+100)) := by
  exact Pressure.tall_bound h hΓ (by unfold Soft.Twist.p; omega) hn hx hv hw ha
    (by unfold seedDegree Soft.Twist.p; omega) hc hl
end Quartz71
end
end

/- QuartzProjectLoan -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Projection
open Module Miss
variable {P Q R : Panel} {d : Exp} {m n l r k : ℕ}
variable {A : I → Frame} {f : K → Polynomial L} {Γ : Finset K} {E : ℕ}
def Allowed (A : I → Frame) (P : Panel) (u : Polynomial L) (z : L) (m : I → ℕ) : Prop :=
  ∀ i, ∃ D : Frame, D.α = (A i).α ∧ D.hit u z ∧ xVar^(m i) ∣ D.shift P
def Loan (A : I → Frame) (P : Panel) (u : Polynomial L) (z : L) : Prop :=
  ∀ (m : I → ℕ), Allowed A P u z m → ∑ i, m i ≤ ht P
theorem Companion.loan (J : Companion P) (hg : GridData A f Γ) {z : K} (hz : z ∈ Γ)
    (hn : sample (f z) (label z) J.Q ≠ 0) : Loan A P (f z) (label z) := by
  intro m hm
  refine (degree_floor hg.injective (hg.degree z hz) hn m ?_).trans J.height
  intro i
  obtain ⟨D,hd,hu,hh⟩ := hm i
  rw [← hd]
  exact D.contact_at hu (J.contact D _ hh)
theorem Companion.charge (J : Companion P) (hg : GridData A f Γ) (hi : Irreducible P)
    (hu : jdeg P = 4) (hv : degreeOf 1 P = 1) (hp : Solves f Γ P)
    (he : degreeOf 3 P ≤ E) (hE : 2130706434 ≤ E) :
    ∃ Δ ⊆ Γ, Γ.card ≤ Δ.card + 109*E ∧ ∀ z ∈ Δ, Loan A P (f z) (label z) := by
  let Ω := Γ.filter fun z => sample (f z) (label z) J.Q = 0
  let Δ := Γ.filter fun z => ¬sample (f z) (label z) J.Q = 0
  have hΩ : Ω ⊆ Γ := filter_subset ..
  have hΔ : Δ ⊆ Γ := filter_subset ..
  have hs : Ω.card + Δ.card = Γ.card := card_filter_add_card_filter_not _
  refine ⟨Δ,hΔ,?_,fun z hz => J.loan hg (hΔ hz) (mem_filter.mp hz).2⟩
  have hd := (cancel_seed P J.slope).trans
    (Nat.add_le_add (J.seed.le.trans he) (Nat.mul_le_mul_left _ he))
  have hc := hg.values hΩ (cancel_ne hi hv J.slope J.independent)
    (cancel_low hv.le _ _) (cancel_degree₄ hu.le J.jet J.slope) hd
    (by decide) (by decide) (fun z hz =>
      cancel_zero J.slope (hp z (hΩ hz)) (mem_filter.mp hz).2)
  omega
theorem Allowed.zero (A : Frame) (P : Panel) (u : Polynomial L) (z : L) :
    ∃ D : Frame, D.α = A.α ∧ D.hit u z ∧ xVar^0 ∣ D.shift P := by
  exact ⟨⟨A.α,u.eval A.α,0⟩,rfl,by simp [Frame.hit,Frame.c],by rw [pow_zero]; exact one_dvd _⟩
end Projection
end Pressure
end Quartz71
end
end

/- QuartzAlternateOrder -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Alternate
open Axis Axis.Flank Germ
variable {P Q : Panel} {A D : Frame} {z : L} {n : ℕ}
structure Branch (P : Panel) (A D : Frame) : Prop where
  ready : Ready (A.move P)
  same : D.α = A.α
  root : ∀ z : L, (top (A.move P)).eval z * (D.c z - A.c z) = (line (A.move P)).eval z
  active : line (A.move P) ≠ 0
theorem Branch.hit (b : Branch P A D) {u : Polynomial L}
    (hs : sample u z P = 0) (hm : ¬ A.hit u z) (hn : (line (A.move P)).eval z ≠ 0) :
    D.hit u z := by
  have ht := residual_root b.ready hs hm
  have he := left_ne_zero_of_mul (ht.trans_ne hn)
  rw [Frame.hit,b.same]
  exact sub_left_inj.mp (mul_left_cancel₀ he (ht.trans (b.root z).symm))
theorem Branch.pulse (b : Branch P A D) (h : xVar^(n+1+1) ∣ D.shift P)
    (hn : (line (A.move P)).eval z ≠ 0) :
    (line (A.move P)).eval z +
      ((line (A.move P)).eval z + (turn (A.move P)).eval z*(D.c z-A.c z))*
        ((n:L)+1) = 0 := by
  let v := Polynomial.C (D.c z)
  let u := v + (Polynomial.X-Polynomial.C D.α)^(n+1)
  have hu : D.hit u z := by simp [Frame.hit,u,v]
  have hv : D.hit v z := Polynomial.eval_C
  have hs := Root.translate (D.contact_at hu h)
  have ht := Root.translate (D.contact_at hv h)
  rw [b.same,← moved A] at hs ht
  have hd : delta A u z - delta A v z = Polynomial.X^(n+1)*1 := by
    rw [delta,delta,sub_sub_sub_cancel_right,← map_sub,show u-v = _ from add_sub_cancel_left ..,
      Polynomial.taylor_pow,b.same,Polynomial.taylor_X_sub_C,mul_one]
  have h₀ : (delta A u z).eval 0 = D.c z-A.c z := by
    rw [delta_zero,← b.same,show u.eval D.α = D.c z from hu]
  have hl := b.root z
  rw [← h₀] at hl
  have hx := obstruction b.ready hd hs ht (right_ne_zero_of_mul (hl.trans_ne hn))
    (by simp) hl
  rw [mul_comm,hl,h₀] at hx
  exact hx
theorem Branch.upper (b : Branch P A D) : ¬ xVar^3 ∣ D.shift P := by
  intro h
  obtain ⟨z,hz⟩ : ∃ z : L, (line (A.move P)).eval z ≠ 0 := by
    by_contra! h
    exact b.active (Polynomial.funext fun z => by rw [h,Polynomial.eval_zero])
  have h₀ := b.pulse (n := 0) ((pow_dvd_pow _ (by decide : 2 ≤ 3)).trans h) hz
  have h₁ := b.pulse (n := 1) h hz
  push_cast at h₀ h₁
  apply hz
  linear_combination 2*h₀-h₁
end Alternate
end Pressure
end Quartz71
end
end

/- QuartzAlternate -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Alternate
open Axis Axis.Flank Germ
variable {P Q : Panel} {A D : Frame} {z : L} {n : ℕ}
def zeroX : Panel →ₐ[L] Panel := bind₁ ![uVar,vVar,0,zVar]
theorem remainder (P : Panel) : xVar ∣ P-zeroX P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [zeroX]
  | add P Q hp hq =>
    rw [map_add,add_sub_add_comm]
    exact dvd_add hp hq
  | mul_X P i hp =>
    rw [map_mul]
    have ht : xVar ∣ MvPolynomial.X i - zeroX (MvPolynomial.X i) := by
      fin_cases i <;> simp [zeroX,uVar,vVar,xVar,zVar]
    rw [show P*MvPolynomial.X i-zeroX P*zeroX (MvPolynomial.X i) =
      (P-zeroX P)*MvPolynomial.X i + zeroX P*(MvPolynomial.X i-zeroX (MvPolynomial.X i)) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right ht _)
theorem Branch.translate (b : Branch P A D) (u : Fin 4 → L) :
    eval u (zeroX (D.shift P)) =
      (insert (Polynomial.C (D.c (u 3)-A.c (u 3))) (Polynomial.C (u 0))
        (u 3) (A.move P)).eval 0 := by
  let l := ((eval u).comp zeroX.toRingHom).comp D.shift.toRingHom
  let r := ((Polynomial.evalRingHom 0).comp
    (insert (Polynomial.C (D.c (u 3)-A.c (u 3))) (Polynomial.C (u 0)) (u 3))).comp A.move.toRingHom
  have he : l = r := by
    apply ringHom_ext
    · intro a
      simp [l,r,zeroX,insert_C]
    · intro i
      fin_cases i
      · change eval u (zeroX (D.shift uVar)) =
          (insert _ _ _ (A.move uVar)).eval 0
        rw [Frame.move_u,map_add,insert_U,Frame.insert_center,Frame.shift_u,
          Frame.center,Frame.c,Frame.c]
        simp [zeroX,uVar,vVar,xVar,zVar]
      · change eval u (zeroX (D.shift vVar)) =
          (insert _ _ _ (A.move vVar)).eval 0
        rw [Frame.move_v,insert_V,Frame.shift_v]
        simp [zeroX,uVar,vVar,xVar,zVar]
      · change eval u (zeroX (D.shift xVar)) =
          (insert _ _ _ (A.move xVar)).eval 0
        rw [Frame.move_x,map_add,insert_X,insert_C,Frame.shift_x,b.same]
        simp [zeroX,uVar,vVar,xVar,zVar]
      · change eval u (zeroX (D.shift zVar)) =
          (insert _ _ _ (A.move zVar)).eval 0
        rw [Frame.move_z,insert_Z,Frame.shift_z]
        simp [zeroX,uVar,vVar,xVar,zVar]
  exact DFunLike.congr_fun he P
theorem Branch.lower (b : Branch P A D) : xVar^1 ∣ D.shift P := by
  have hh : zeroX (D.shift P) = 0 := by
    apply MvPolynomial.funext
    intro u
    rw [b.translate,b.ready.value,Polynomial.eval_C,b.root,sub_self,mul_zero,map_zero]
  have hr := remainder (D.shift P)
  rwa [pow_one,← sub_zero (D.shift P),← hh]
theorem Branch.exact (b : Branch P A D) :
    ∃ n, 1 ≤ n ∧ n ≤ 2 ∧ xVar^n ∣ D.shift P ∧ ¬ xVar^(n+1) ∣ D.shift P := by
  by_cases h : xVar^2 ∣ D.shift P
  · exact ⟨2,by decide,by decide,h,b.upper⟩
  · exact ⟨1,by decide,by decide,b.lower,h⟩
end Alternate
end Pressure
end Quartz71
end
end

/- QuartzAlternateLine -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Alternate
open Axis Axis.Flank Germ
variable {P Q : Panel} {A D : Frame} {z : L} {n : ℕ}
theorem leading (W : Root P z) (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (ht : xVar^4 ∣ A.shift P) (h : Ready (A.move P)) :
    W.R.derivative.eval A.α * W.Q.eval A.α = 6*(turn (A.move P)).eval z ∧
    W.R.derivative.eval A.α * W.N.eval A.α =
        2*(line (A.move P)).eval z - 6*(turn (A.move P)).eval z*A.c z := by
  have hr : W.R.eval A.α = 0 := Polynomial.dvd_iff_isRoot.mp (W.trace₄ A hu hv ht)
  have he (u : Polynomial L) := tip_derivative W hu hv h u
  simp only [W.line hu hv,Polynomial.derivative_mul,Polynomial.eval_add,Polynomial.eval_mul,
    hr,zero_mul,add_zero,Root.adjust] at he
  have h₀ := he 0
  have h₁ := he 1
  rw [Polynomial.eval_zero] at h₀
  rw [Polynomial.eval_one] at h₁
  constructor
  · linear_combination h₁ - h₀
  · linear_combination h₀
theorem fits (W : Root P z) (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (ht : xVar^4 ∣ A.shift P) (h : Ready (A.move P)) :
    W.Q.eval A.α * (line (A.move P)).eval z =
      3*(turn (A.move P)).eval z * (W.N.eval A.α + W.Q.eval A.α*A.c z) := by
  obtain ⟨h₁,h₂⟩ := leading W hu hv ht h
  apply mul_left_cancel₀ Rigid.double_nz
  linear_combination W.N.eval A.α*h₁ - W.Q.eval A.α*h₂
theorem many_zero {Δ : Finset K} {s : Polynomial L}
    (hh : s.natDegree < Δ.card) (hs : ∀ y ∈ Δ, s.eval (label y) = 0) : s = 0 := by
  by_contra hn
  have hd : Δ.image label ⊆ s.roots.toFinset := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hn).mpr (hs _ hx))
  have hc := (card_le_card hd).trans ((Multiset.toFinset_card_le _).trans
    (Polynomial.card_roots' s))
  rw [card_image_of_injective _ label.injective] at hc
  exact hh.not_ge hc
end Alternate
end Pressure
end Quartz71
end
end

/- QuartzAlternateFixed -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Alternate
open Axis Axis.Flank Germ
variable {P Q : Panel} {A D : Frame} {z : L} {n : ℕ}
open Axis.Shared (Fixed)
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {h : Input r g t B V F a w} {E : ℕ} (C₀ : Fixed h E)
theorem derived (hs : turn (A.move C₀.P) ≠ 0)
    (ht : xVar^4 ∣ A.shift C₀.P) :
    C₀.D.Q.eval A.α ≠ 0 := by
  intro hz
  apply hs
  apply many_zero (Δ := C₀.Δ)
  · have hr := C₀.reduction
    have hd := C₀.size
    have he := C₀.lower
    exact (Apex.face_degree ..).trans_lt ((A.move_seed _).trans_lt
      ((Nat.add_le_add_left C₀.jet.le _).trans_lt (C₀.seed.trans_lt (by omega))))
  · intro y hy
    obtain ⟨_,_,T,_,hs,_,_⟩ := C₀.pairs y hy
    have ht' := (leading T C₀.jet.le C₀.slope_deg.le ht
      (ready C₀.irr C₀.jet.le C₀.slope_deg ht)).1
    rw [hs,C₀.sameQ,hz,mul_zero,eq_comm] at ht'
    exact (mul_eq_zero.mp ht').resolve_left Rigid.six_nz
def other (A : Frame) (c : L) : Frame :=
  ⟨A.α,A.c₀+3*c*((C₀.D.N 0).eval A.α/C₀.D.Q.eval A.α + A.c₀),
    A.c₁+3*c*(((C₀.D.N 1).eval A.α-(C₀.D.N 0).eval A.α)/C₀.D.Q.eval A.α + A.c₁)⟩
theorem other_at (z c : L) (hs : C₀.D.Q.eval A.α ≠ 0) :
    C₀.D.Q.eval A.α * ((other C₀ A c).c z - A.c z) =
      3*c*((C₀.D.N z).eval A.α + C₀.D.Q.eval A.α*A.c z) := by
  rw [C₀.D.affine z,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_sub,
    Polynomial.eval_C]
  simp only [other,Frame.c]
  field_simp
  ring
theorem branch (ht : xVar^4 ∣ A.shift C₀.P)
    (hk : line (A.move C₀.P) ≠ 0) (hv : top (A.move C₀.P) ≠ 0)
    {c : L} (hn : c ≠ 0)
    (hc : turn (A.move C₀.P) = Polynomial.C c * top (A.move C₀.P)) :
    Branch C₀.P A (other C₀ A c) := by
  have hh := ready C₀.irr C₀.jet.le C₀.slope_deg ht
  have hs := derived C₀ (hc.trans_ne (mul_ne_zero (Polynomial.C_ne_zero.mpr hn) hv)) ht
  let D := other C₀ A c
  let R := Polynomial.C (D.c₀-A.c₀) + Polynomial.C (D.c₁-A.c₁) * Polynomial.X
  have hd : R.natDegree ≤ 1 := Polynomial.natDegree_add_le_of_degree_le
    (by simp) (Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_C,Polynomial.natDegree_X]))
  have he (z : L) : R.eval z = D.c z - A.c z := by
    simp only [R,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
      Frame.c]
    ring
  refine ⟨hh,rfl,?_,hk⟩
  have hzero : top (A.move C₀.P)*R - line (A.move C₀.P) = 0 := by
    apply many_zero (Δ := C₀.Δ)
    · have hr := C₀.reduction
      have hl := C₀.size
      have hE := C₀.lower
      have hm := (A.move_seed _).trans ((Nat.add_le_add_left C₀.jet.le _).trans C₀.seed)
      have hv' := (Apex.face_degree (A.move C₀.P) 4 0 0).trans hm
      have hk' := (Apex.face_degree (A.move C₀.P) 2 1 1).trans hm
      unfold top line
      exact (Polynomial.natDegree_sub_le ..).trans_lt
        (max_lt (Polynomial.natDegree_mul_le.trans_lt (by omega)) (by omega))
    · intro y hy
      obtain ⟨_,_,T,hT,hQ,_,_⟩ := C₀.pairs y hy
      have hp := fits T C₀.jet.le C₀.slope_deg.le ht hh
      rw [hT,hQ,C₀.sameQ,hc,Polynomial.eval_mul,Polynomial.eval_C] at hp
      rw [Polynomial.eval_sub,Polynomial.eval_mul,he,sub_eq_zero]
      apply mul_left_cancel₀ hs
      change _ * (_*((other C₀ A c).c _ - _)) = _
      linear_combination (top (A.move C₀.P)).eval (label y) * other_at C₀ (label y) c hs - hp
  intro z
  have hp := congrArg (Polynomial.eval z) (sub_eq_zero.mp hzero)
  rw [Polynomial.eval_mul,he] at hp
  exact hp
end Alternate
end Pressure
end Quartz71
end
end

/- QuartzPulseDifference -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Pulse
open Axis Axis.Flank Germ
variable {P Q : Panel} {A D : Frame} {z : L} {n : ℕ}
variable {u v d : Polynomial L} {g : ℕ}
def mode (P : Panel) (i : ℕ) :=
  Polynomial.C ((i:L)+1)*top P + Polynomial.C (i:L)*turn P
theorem mode_at (P : Panel) (i : ℕ) (z : L) :
    (mode P i).eval z = ((i:L)+1)*(top P).eval z + (i:L)*(turn P).eval z := by
  rw [mode,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_C]
theorem principal (h : Ready P) (hu : u-v = Polynomial.X^(n+1)*d)
    (hl : (top P).eval z*u.eval 0 = (line P).eval z) :
    (sample u z P).coeff (n+1) - (sample v z P).coeff (n+1) =
      d.eval 0 * (u.eval 0)^3 * (mode P (n+1)).eval z := by
  obtain ⟨Q,hQ⟩ := h.form
  have hd : Polynomial.X^(n+1) ∣ u-v := ⟨d,hu⟩
  have hh := derivative_diff hu
  have hd' : Polynomial.X^n ∣ u.derivative-v.derivative := ⟨_,hh⟩
  have hh' := sample_congr ((pow_dvd_pow _ (Nat.le_succ _)).trans hd) hd' Q z
  have h₁ : Polynomial.X^(n+1+1) ∣ Polynomial.X *
      ((small P z u-small P z v) + (ramp P z u-ramp P z v)*v.derivative) := by
    rw [pow_succ']
    exact mul_dvd_mul dvd_rfl (dvd_add (small_congr hd ..)
      (dvd_mul_of_dvd_left (ramp_congr hd ..) _))
  have h₂ : Polynomial.X^(n+1+1) ∣ Polynomial.X^2 * (sample u z Q - sample v z Q) := by
    rw [show n+1+1 = 2+n by omega,pow_add]
    exact mul_dvd_mul dvd_rfl hh'
  have he : (sample u z P-sample v z P -
      Polynomial.X*((small P z u-small P z v) + (ramp P z u-ramp P z v)*v.derivative)) -
      Polynomial.X^2*(sample u z Q-sample v z Q) =
      Polynomial.X^(n+1) * (d*difference P z u v + ramp P z u*leading n d) := by
    simp only [sample]
    rw [hQ u u.derivative,hQ v v.derivative]
    rw [pow_succ]
    linear_combination lower_diff P z u v + difference P z u v*hu +
      Polynomial.X*ramp P z u*hh
  have hc (p : Polynomial L) (hp : Polynomial.X^(n+1+1) ∣ p) :
      p.coeff (n+1) = 0 := Polynomial.X_pow_dvd_iff.mp hp _ (by omega)
  have he' := congrArg (fun p : Polynomial L => p.coeff (n+1)) he
  simp only [Polynomial.coeff_sub,hc _ h₁,hc _ h₂,sub_zero,Polynomial.coeff_X_pow_mul',
    le_refl,ite_true,tsub_self,Polynomial.coeff_zero_eq_eval_zero] at he'
  have h₀ : u.eval 0 = v.eval 0 := by
    have hh := congrArg (Polynomial.eval 0) hu
    apply sub_eq_zero.mp
    simpa using hh
  rw [he',mode_at]
  simp only [difference,ramp,leading,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_C,Polynomial.eval_X,← h₀,
    ← hl,Nat.cast_add,Nat.cast_one]
  ring
end Pulse
end Pressure
end Quartz71
end
end

/- QuartzPulseMode -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Pulse
open Axis Axis.Flank Germ
variable {P Q : Panel} {A D : Frame} {z : L} {n : ℕ}
variable {u v d : Polynomial L} {g : ℕ}
variable {E i : ℕ}
def den (P : Panel) (g : ℕ) : Polynomial L :=
  line P ^ 3 * ∏ j ∈ Icc 1 g, mode P j
def quotient (P : Panel) (g i : ℕ) : Polynomial L :=
  ∏ j ∈ (Icc 1 g).erase i, mode P j
theorem den_eq (hi : i ∈ Icc 1 g) :
    den P g = line P^3 * mode P i * quotient P g i := by
  rw [den,quotient,mul_assoc,mul_prod_erase _ _ hi]
theorem mode_degree (he : degreeOf 3 P ≤ E) (i : ℕ) : (mode P i).natDegree ≤ E := by
  refine (Polynomial.natDegree_add_le ..).trans (max_le ?_ ?_)
  · exact (Polynomial.natDegree_C_mul_le ..).trans ((Apex.face_degree ..).trans he)
  · exact (Polynomial.natDegree_C_mul_le ..).trans ((Apex.face_degree ..).trans he)
theorem den_degree (he : degreeOf 3 P ≤ E) (g : ℕ) :
    (den P g).natDegree ≤ (g+3)*E := by
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [add_comm g,add_mul,Polynomial.natDegree_pow]
  refine Nat.add_le_add (Nat.mul_le_mul_left _ ((Apex.face_degree ..).trans he))
    ((Polynomial.natDegree_prod_le ..).trans ?_)
  simpa only [sum_const,smul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
    using sum_le_sum (s := Icc 1 g) (fun i _ => mode_degree he i)
theorem quotient_degree (he : degreeOf 3 P ≤ E) (hi : i ∈ Icc 1 g) :
    (quotient P g i).natDegree ≤ (g-1)*E := by
  refine (Polynomial.natDegree_prod_le ..).trans ?_
  simpa only [sum_const,smul_eq_mul,card_erase_of_mem hi,Nat.card_Icc,Nat.add_sub_cancel]
    using sum_le_sum (s := (Icc 1 g).erase i) (fun j _ => mode_degree he j)
theorem solved (h : Ready P) (hl : (top P).eval z*u.eval 0 = (line P).eval z)
    (hs : sample u z P = 0) (hi : i ∈ Icc 1 g) :
    (top P).eval z * (den P g).eval z * u.coeff i =
      - (quotient P g i).eval z * ((top P).eval z)^4 *
        (sample (u.erase i) z P).coeff i := by
  obtain _|n := i
  · simp at hi
  have he : u-u.erase (n+1) = Polynomial.X^(n+1)*Polynomial.C (u.coeff (n+1)) := by
    rw [sub_eq_iff_eq_add,mul_comm,Polynomial.C_mul_X_pow_eq_monomial,Polynomial.monomial_add_erase]
  have hh := principal h he hl
  rw [hs,Polynomial.coeff_zero,zero_sub,Polynomial.eval_C] at hh
  rw [den_eq hi,Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_pow,← hl]
  linear_combination -(quotient P g (n+1)).eval z * ((top P).eval z)^4 * hh
end Pulse
end Pressure
end Quartz71
end
end

/- QuartzPulseBand -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Pulse
open Axis Axis.Flank Germ
variable {ι : Type} {u v : ι → L} {a b m n j k : ℕ}
structure Scale (ι : Type) where
  z : ι → L
  D : Polynomial L
  R : ℕ
  bound : D.natDegree ≤ R
namespace Scale
variable {s : Scale ι}
def Cover (s : Scale ι) (n b : ℕ) (u : ι → L) : Prop :=
  ∃ p : Polynomial L, p.natDegree ≤ n*s.R + b ∧
    ∀ i, p.eval (s.z i) = (s.D.eval (s.z i))^n * u i
theorem base (s : Scale ι) {p : Polynomial L} (hb : p.natDegree ≤ b) :
    s.Cover 0 b (fun i => p.eval (s.z i)) := by
  exact ⟨p,by simpa using hb,by simp⟩
theorem scalar (s : Scale ι) (x : L) : s.Cover 0 0 (fun _ => x) := by
  exact ⟨Polynomial.C x,by simp,by simp⟩
theorem Cover.enlarge (hu : s.Cover n b u) (hn : n ≤ m) (hb : b ≤ a) : s.Cover m a u := by
  obtain ⟨p,hp,he⟩ := hu
  refine ⟨s.D^(m-n)*p,Polynomial.natDegree_mul_le.trans ?_,fun i => ?_⟩
  · rw [Polynomial.natDegree_pow]
    have hd := Nat.mul_le_mul_left (m-n) s.bound
    rw [Nat.sub_mul _ _ s.R] at hd
    have hm := Nat.mul_le_mul_right s.R hn
    omega
  · rw [Polynomial.eval_mul,Polynomial.eval_pow,he,← mul_assoc,← pow_add,Nat.sub_add_cancel hn]
theorem Cover.mono (hu : s.Cover n b u) (he : ∀ i, u i = v i) : s.Cover n b v :=
  funext he ▸ hu
theorem zero (s : Scale ι) (n b : ℕ) : s.Cover n b (fun _ => 0) :=
  (s.scalar 0).enlarge (Nat.zero_le _) (Nat.zero_le _)
theorem Cover.add (hu : s.Cover n b u) (hv : s.Cover n b v) :
    s.Cover n b (fun i => u i + v i) := by
  obtain ⟨p,hp,he⟩ := hu
  obtain ⟨q,hq,hf⟩ := hv
  refine ⟨p+q,Polynomial.natDegree_add_le_of_degree_le hp hq,fun i => ?_⟩
  rw [Polynomial.eval_add,he,hf,mul_add]
theorem Cover.mul (hu : s.Cover n b u) (hv : s.Cover m a v) :
    s.Cover (n+m) (b+a) (fun i => u i * v i) := by
  obtain ⟨p,hp,he⟩ := hu
  obtain ⟨q,hq,hf⟩ := hv
  refine ⟨p*q,Polynomial.natDegree_mul_le.trans ?_,fun i => ?_⟩
  · rw [add_mul]
    omega
  · rw [Polynomial.eval_mul,he,hf,pow_add]
    ring
theorem Cover.neg (hu : s.Cover n b u) : s.Cover n b (fun i => -u i) := by
  simpa using ((s.scalar (-1)).mul hu)
theorem Cover.pow (hu : s.Cover n b u) (j : ℕ) : s.Cover (j*n) (j*b) (fun i => u i ^ j) := by
  induction j with
  | zero => simpa using s.scalar 1
  | succ j ih => simpa only [Nat.succ_mul,pow_succ] using ih.mul hu
theorem sum {α : Type} (T : Finset α) (F : α → ι → L)
    (hu : ∀ j ∈ T, s.Cover n b (F j)) : s.Cover n b (fun i => ∑ j ∈ T, F j i) := by
  induction T using Finset.induction_on with
  | empty => simpa only [sum_empty] using s.zero n b
  | @insert a T ha ih =>
    simp only [sum_insert ha]
    exact (hu a (mem_insert_self ..)).add (ih fun j hj => hu j (mem_insert_of_mem hj))
end Scale
end Pulse
end Pressure
end Quartz71
end
end

/- QuartzPulseSeries -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Pulse
open Axis Axis.Flank Germ
variable {ι : Type} {u v : ι → L} {a b m n j k : ℕ}
structure Growth where
  J : ℕ
  cost : ℕ → ℕ
  super : ∀ i j, i+j ≤ J → cost i + cost j ≤ cost (i+j)
namespace Scale
variable {s : Scale ι} {c : Growth} {F G : ι → Polynomial L}
def Series (s : Scale ι) (c : Growth) (n b : ℕ) (F : ι → Polynomial L) : Prop :=
  ∀ j, j ≤ c.J → s.Cover (c.cost j+n) b (fun i => (F i).coeff j)
theorem Series.enlarge (hF : s.Series c n b F) (hn : n ≤ m) (hb : b ≤ a) :
    s.Series c m a F := fun j hj => (hF j hj).enlarge (Nat.add_le_add_left hn _) hb
theorem Series.mono (hF : s.Series c n b F) (he : ∀ i, F i = G i) : s.Series c n b G :=
  funext he ▸ hF
theorem const (hu : s.Cover n b u) : s.Series c n b (fun i => Polynomial.C (u i)) := by
  intro j _
  by_cases hj : j = 0
  · subst j
    simpa only [Polynomial.coeff_C_zero] using hu.enlarge (Nat.le_add_left n (c.cost 0)) le_rfl
  · simpa only [Polynomial.coeff_C,if_neg (Ne.symm hj),if_neg hj] using s.zero (c.cost j+n) b
theorem fixed (s : Scale ι) (p : Polynomial L) : s.Series c 0 0 (fun _ => p) :=
  fun j _ => (s.scalar (p.coeff j)).enlarge (Nat.zero_le _) le_rfl
theorem Series.mul (hF : s.Series c n b F) (hG : s.Series c m a G) :
    s.Series c (n+m) (b+a) (fun i => F i * G i) := by
  intro j hj
  simp only [Polynomial.coeff_mul]
  refine Scale.sum (Finset.antidiagonal j)
    (fun d i => (F i).coeff d.1 * (G i).coeff d.2) ?_
  intro d hd
  have h := Finset.mem_antidiagonal.mp hd
  have hc := c.super d.1 d.2 (h.le.trans hj)
  rw [h] at hc
  exact ((hF d.1 (by omega)).mul (hG d.2 (by omega))).enlarge (by omega) le_rfl
theorem Series.pow (hF : s.Series c n b F) (j : ℕ) :
    s.Series c (j*n) (j*b) (fun i => F i ^ j) := by
  induction j with
  | zero => simpa using s.fixed (c := c) 1
  | succ j ih => simpa only [Nat.succ_mul,pow_succ] using ih.mul hF
theorem series_sum {α : Type} (T : Finset α) (G : α → ι → Polynomial L)
    (hu : ∀ j ∈ T, s.Series c n b (G j)) :
    s.Series c n b (fun i => ∑ j ∈ T, G j i) := by
  intro j hj
  simp only [Polynomial.finsetSum_coeff]
  exact Scale.sum T (fun d i => (G d i).coeff j) fun d hd => hu d hd j hj
end Scale
end Pulse
end Pressure
end Quartz71
end
end

/- QuartzPulseRead -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Pulse
open Axis Axis.Flank Germ
variable {ι : Type} {u v : ι → L} {a b m n j k : ℕ}
namespace Scale
variable {s : Scale ι} {c : Growth} {F G : ι → Polynomial L}
variable {P : Panel} {t q E B w e : ℕ} {a : ι → L}
theorem read (hU : s.Series c 0 E (fun i => Polynomial.C (a i)*F i))
    (hV : s.Series c q E (fun i => Polynomial.C (a i)*(Polynomial.X^t*G i)))
    (ha : s.Cover 0 E a)
    (hu : jdeg P ≤ B) (hv : degreeOf 1 P * q ≤ w) (he : degreeOf 3 P ≤ e)
    (hx : ∀ d ∈ P.support, t*d 1 ≤ d 2) :
    s.Series c w (e+B*E)
      (fun i => Polynomial.C (a i)^B * insert (F i) (G i) (s.z i) P) := by
  have hz := const (c := c) (s.base (p := Polynomial.X) (by simp : (Polynomial.X : Polynomial L).natDegree ≤ 1))
  rw [P.as_sum]
  simp only [map_sum,Finset.mul_sum,insert_monomial]
  refine series_sum P.support (fun d i => Polynomial.C (a i)^B * (Polynomial.C (P.coeff d) *
    (F i^(d 0) * G i^(d 1) * Polynomial.X^(d 2) * Polynomial.C (s.z i)^(d 3)))) ?_
  intro d hd
  have hd₀ := jdeg_le.mp hu d hd
  have hd₁ := (Nat.mul_le_mul_right q (le_degreeOf_of_mem_support 1 hd)).trans hv
  have hd₃ := (le_degreeOf_of_mem_support 3 hd).trans he
  have hc := (const (c := c) (s.scalar (P.coeff d))).mul
    (((((hU.pow (d 0)).mul (hV.pow (d 1))).mul
      ((const ha).pow (B-(d 0+d 1)))).mul (s.fixed (Polynomial.X^(d 2-t*d 1)))).mul
      (hz.pow (d 3)))
  refine (hc.enlarge ?_ ?_).mono ?_
  · simpa using hd₁
  · have h₀ := Nat.mul_le_mul_right E hd₀
    simp only [Nat.add_mul,Nat.sub_mul,zero_add,add_zero,mul_one] at h₀ ⊢
    omega
  · intro i
    rw [Polynomial.eval_X,mul_pow,mul_pow,mul_pow,← pow_mul]
    conv_rhs =>
      rw [← Nat.sub_add_cancel hd₀,pow_add,pow_add,
        ← Nat.sub_add_cancel (hx d hd),pow_add]
    ring
theorem derivative_bound (hh : Ready P) :
    ∀ d ∈ P.support, 1*d 1 ≤ d 2 := by
  intro d hd
  by_contra! he
  have hu := jdeg_le.mp hh.jet d hd
  have hv := degreeOf_le_iff.mp hh.slope d hd
  have hz := Apex.face_ne hd
  rw [show d 1 = 1 by omega,show d 2 = 0 by omega] at hz
  exact hz (Apex.lead_face hh.slope ((pow_dvd_pow _ (show d 0+1 ≤ 4 by omega)).trans hh.order))
end Scale
end Pulse
end Pressure
end Quartz71
end
end

/- QuartzPulseStep -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Pulse
open Axis Axis.Flank Germ
variable {ι : Type} {u v : ι → L} {a b m n j k : ℕ}
namespace Scale
variable {s : Scale ι} {c : Growth} {F G : ι → Polynomial L}
variable {P : Panel} {t q E B w e : ℕ} {a : ι → L}
def prior (j : ℕ) : Growth where
  J := j
  cost i := if i = j then 2*i-2 else 2*i-1
  super := by intro i k h; split_ifs <;> omega
def twice (j : ℕ) : Growth where
  J := j
  cost i := 2*i
  super := by intro i k h; omega
theorem earlier (hh : ∀ k < j, s.Cover (2*k-1) E (fun i => a i * (F i).coeff k)) :
    s.Series (prior j) 0 E (fun i => Polynomial.C (a i)*(F i).erase j) := by
  intro k hk
  change k ≤ j at hk
  rcases lt_or_eq_of_le hk with h|rfl
  · simpa only [Polynomial.coeff_C_mul,Polynomial.coeff_erase,prior,ite_eq_right h.ne,add_zero]
      using hh k h
  · simp only [Polynomial.coeff_C_mul,Polynomial.coeff_erase,ite_true,mul_zero]
    exact s.zero _ _
theorem Series.euler (hh : s.Series c 0 E (fun i => Polynomial.C (a i)*F i)) :
    s.Series c 0 E (fun i => Polynomial.C (a i)*(Polynomial.X*(F i).derivative)) := by
  intro j hj
  obtain _|k := j
  · simp only [Polynomial.coeff_C_mul,Polynomial.coeff_X_mul_zero,mul_zero]
    exact s.zero _ _
  · have he := (hh _ hj).mul (s.scalar ((k:L)+1))
    simpa only [Polynomial.coeff_C_mul,Polynomial.coeff_X_mul,Polynomial.coeff_derivative,
      mul_assoc,add_zero] using he
theorem later (hh : ∀ k ≤ j+1, s.Cover (2*k-1) E (fun i => a i * (F i).coeff k)) :
    s.Series (twice j) 0 E (fun i => Polynomial.C (a i)*F i) ∧
    s.Series (twice j) 1 E (fun i => Polynomial.C (a i)*(Polynomial.X^0*(F i).derivative)) := by
  constructor
  · intro k hk
    change k ≤ j at hk
    simp only [Polynomial.coeff_C_mul]
    exact (hh k (by omega)).enlarge (by simp only [twice]; omega) le_rfl
  · intro k hk
    change k ≤ j at hk
    have he := (hh (k+1) (by omega)).mul (s.scalar ((k:L)+1))
    simpa only [Polynomial.coeff_C_mul,pow_zero,one_mul,Polynomial.coeff_derivative,
      mul_assoc,add_zero,twice,show 2*(k+1)-1 = 2*k+1 by omega] using he
end Scale
end Pulse
end Pressure
end Quartz71
end
end

/- QuartzPulseRule -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Pulse
open Axis Axis.Flank Germ
variable {ι : Type} {u v : ι → L} {a b m n j k : ℕ}
namespace Scale
variable {s : Scale ι} {c : Growth} {F G : ι → Polynomial L}
variable {P : Panel} {t q E B w e : ℕ} {a : ι → L}
theorem earlier_read (h : Ready P) (he : degreeOf 3 P ≤ E)
    (ha : s.Cover 0 E a)
    (hh : ∀ k < j, s.Cover (2*k-1) E (fun i => a i * (F i).coeff k)) :
    s.Cover (2*j-2) (E+4*E)
      (fun i => (a i)^4 * (sample ((F i).erase j) (s.z i) P).coeff j) := by
  have hu := earlier hh
  have hv := hu.euler
  have hm := read (t := 1) (G := fun i => Polynomial.derivative ((F i).erase j)) (q := 0)
    hu (by simpa only [pow_one] using hv) ha h.jet
    (w := 0) (by simp) he (derivative_bound h)
  have hr := hm j le_rfl
  simp only [prior,ite_true,add_zero] at hr
  refine hr.mono fun i => ?_
  rw [← map_pow,Polynomial.coeff_C_mul]
  rfl
theorem Cover.successor {a : ℕ} (hv : s.Cover n b v)
    (hb : b ≤ s.R + a) (hu : ∀ i, v i = s.D.eval (s.z i) * u i) :
    s.Cover (n+1) a u := by
  obtain ⟨p,hp,he⟩ := hv
  refine ⟨p,by rw [Nat.succ_mul]; omega,fun i => ?_⟩
  rw [he,hu,pow_succ,mul_assoc]
end Scale
end Pulse
end Pressure
end Quartz71
end
end

/- QuartzPulseCurve -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Pulse
open Axis Axis.Flank Germ
variable {ι : Type} {u v : ι → L} {a b m n j k : ℕ}
namespace Scale
variable {s : Scale ι} {c : Growth} {F G : ι → Polynomial L}
variable {P : Panel} {t q E B w e : ℕ} {a : ι → L}
variable {g : ℕ}
theorem recurrence (h : Ready P) (he : degreeOf 3 P ≤ E)
    (hD : s.D = den P g) (hR : s.R = (g+3)*E)
    (hl : ∀ i, (top P).eval (s.z i)*(F i).eval 0 = (line P).eval (s.z i))
    (hs : ∀ i, sample (F i) (s.z i) P = 0) (hj : j ≤ g) :
    s.Cover (2*j-1) E (fun i => (top P).eval (s.z i)*(F i).coeff j) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases hzero : j = 0
    · subst j
      refine (s.base ((Apex.face_degree P 2 1 1).trans he)).mono fun i => ?_
      rw [Polynomial.coeff_zero_eq_eval_zero]
      exact (hl _).symm
    have hm : j ∈ Icc 1 g := mem_Icc.mpr ⟨by omega,hj⟩
    have ha : s.Cover 0 E (fun i => (top P).eval (s.z i)) :=
      s.base ((Apex.face_degree ..).trans he)
    have hx := earlier_read h he ha (F := F) (j := j) (fun k hk => ih k hk (by omega))
    have hr := (s.base (quotient_degree he hm)).neg.mul hx
    rw [zero_add] at hr
    rw [show 2*j-1 = 2*j-2+1 by omega]
    refine hr.successor ?_ (fun i => ?_)
    · have hh := Nat.mul_le_mul_right E (show 1 ≤ g by omega)
      rw [hR,Nat.add_mul,Nat.sub_mul]
      omega
    · rw [hD]
      linear_combination -(solved h (hl i) (hs i) hm)
theorem test {Q : Panel} (h : Ready P) (he : degreeOf 3 P ≤ E)
    (hD : s.D = den P g) (hR : s.R = (g+3)*E)
    (hl : ∀ i, (top P).eval (s.z i)*(F i).eval 0 = (line P).eval (s.z i))
    (hs : ∀ i, sample (F i) (s.z i) P = 0) (hj : j < g)
    (hu : jdeg Q ≤ B) (hv : degreeOf 1 Q ≤ w) (hq : degreeOf 3 Q ≤ e) :
    s.Cover (2*j+w) (e+B*E) (fun i =>
      (top P).eval (s.z i)^B * (sample (F i) (s.z i) Q).coeff j) := by
  have ha : s.Cover 0 E (fun i => (top P).eval (s.z i)) :=
    s.base ((Apex.face_degree ..).trans he)
  obtain ⟨hU,hV⟩ := later (F := F) (a := fun i => (top P).eval (s.z i)) (j := j)
    (fun k hk => recurrence h he hD hR hl hs (hk.trans hj))
  have hr := read hU hV ha hu (by simpa only [mul_one] using hv) hq (by simp)
  refine (hr j le_rfl).mono fun i => ?_
  dsimp only
  rw [← map_pow,Polynomial.coeff_C_mul]
  rfl
end Scale
end Pulse
end Pressure
end Quartz71
end
end

/- QuartzPulseCode -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Pulse
open Axis Axis.Flank Germ
variable {ι : Type} {u v : ι → L} {a b m n j k : ℕ}
namespace Scale
variable {s : Scale ι} {c : Growth} {F G : ι → Polynomial L}
variable {P : Panel} {t q E B w e : ℕ} {a : ι → L}
open Module
def evaluate (s : Scale ι) (d : ℕ) : Polynomial.degreeLT L (d+1) →ₗ[L] (ι → L) where
  toFun p i := p.val.eval (s.z i)
  map_add' p q := by
    funext i
    simp [Polynomial.eval_add]
  map_smul' c p := by
    funext i
    simp [Polynomial.eval_smul]
def code (s : Scale ι) (d : ℕ) := LinearMap.range (s.evaluate d)
instance finite (s : Scale ι) (d : ℕ) : Module.Finite L (s.code d) := by
  unfold code
  infer_instance
theorem rank (s : Scale ι) (d : ℕ) : finrank L (s.code d) ≤ d+1 := by
  refine (LinearMap.finrank_range_le _).trans ?_
  rw [(Polynomial.degreeLTEquiv L (d+1)).finrank_eq,finrank_pi,Fintype.card_fin]
theorem Cover.member (hu : s.Cover n b u) :
    (fun i => (s.D.eval (s.z i))^n * u i) ∈ s.code (n*s.R+b) := by
  obtain ⟨p,hp,he⟩ := hu
  refine ⟨⟨p,Polynomial.mem_degreeLT.mpr ?_⟩,funext he⟩
  by_cases hn : p = 0
  · rw [hn,Polynomial.degree_zero]
    exact WithBot.bot_lt_coe _
  · exact (Polynomial.natDegree_lt_iff_degree_lt hn).mp (Nat.lt_succ_of_le hp)
def scaleAt (s : Scale ι) (F : ι → Polynomial L) (a : ι → L) (j w B : ℕ) :
    Panel →ₗ[L] (ι → L) where
  toFun Q i := (s.D.eval (s.z i))^(2*j+w) * (a i ^ B * (sample (F i) (s.z i) Q).coeff j)
  map_add' Q R := by
    funext i
    simp only [map_add,Polynomial.coeff_add,mul_add,Pi.add_apply]
  map_smul' c Q := by
    funext i
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul]
    rw [← C_mul',map_mul,sample,insert_C,Polynomial.coeff_C_mul]
    ring
end Scale
end Pulse
end Pressure
end Quartz71
end
end

/- QuartzPulseSite -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Pulse
open Axis Axis.Flank Germ
variable {P Q : Panel} {A D : Frame} {z : L} {n : ℕ}
open Module
variable {f : K → Polynomial L} {Γ : Finset K} {g E B w S h j : ℕ}
structure Site (P : Panel) (A : Frame) (f : K → Polynomial L) (Γ : Finset K) (E g : ℕ) : Prop where
  ready : 0 < g → Ready (A.move P)
  degree : degreeOf 3 (A.move P) ≤ E
  solves : Solves f Γ P
namespace Site
def misses (A : Frame) (f : K → Polynomial L) (Γ : Finset K) :=
  Γ.filter fun y => ¬A.hit (f y) (label y)
def trajectory (A : Frame) (f : K → Polynomial L) (Γ : Finset K) (y : misses A f Γ) :=
  delta A (f y) (label y)
variable (H : Site P A f Γ E g)
def scale : Scale (misses A f Γ) where
  z y := label y
  D := den (A.move P) g
  R := (g+3)*E
  bound := den_degree H.degree _
def symbol (P : Panel) (A : Frame) (f : K → Polynomial L) (Γ : Finset K)
    (y : misses A f Γ) := (top (A.move P)).eval (label y)
theorem read {Q : Panel} (hQ : Q ∈ box B w S h) (hj : j < g) :
    H.scale.scaleAt (trajectory A f Γ) (symbol P A f Γ) j w B (A.move Q) ∈
      H.scale.code ((2*j+w)*((g+3)*E)+(S+B+B*E)) := by
  have hu : jdeg Q ≤ B := jdeg_le.mpr fun d hd => (mem_box.mp hQ d hd).1
  have hv : degreeOf 1 Q ≤ w := degreeOf_le_iff.mpr fun d hd => (mem_box.mp hQ d hd).2.1
  have he : degreeOf 3 Q ≤ S := degreeOf_le_iff.mpr fun d hd => (mem_box.mp hQ d hd).2.2.1.le
  have hr := H.ready (Nat.zero_le j |>.trans_lt hj)
  refine Scale.Cover.member (Scale.test (s := H.scale) (F := trajectory A f Γ)
    hr H.degree rfl rfl ?_ ?_ hj ((A.move_jdeg Q).trans hu) ((A.move_slope Q).trans hv)
    ((A.move_seed Q).trans (Nat.add_le_add he hu)))
  · intro i
    rw [trajectory,delta_zero]
    obtain ⟨hi,hmiss⟩ := mem_filter.mp i.property
    exact residual_root hr (H.solves _ hi) hmiss
  · intro i
    rw [trajectory,show H.scale.z i = label i from rfl,moved,H.solves _ (mem_filter.mp i.property).1,map_zero]
end Site
end Pulse
end Pressure
end Quartz71
end
end

/- QuartzPulseReport -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Pulse
open Axis Axis.Flank Germ
variable {P Q : Panel} {A D : Frame} {z : L} {n : ℕ}
open Module
variable {f : K → Polynomial L} {Γ : Finset K} {g E B w S h j : ℕ}
namespace Site
variable (H : Site P A f Γ E g)
def cost (B w S E g : ℕ) : ℕ :=
  g*(S+B+B*E+1)+(g*(g-1)+g*w)*((g+3)*E)
abbrev Report (B w S : ℕ) (H : Site P A f Γ E g) :=
  (j : Fin g) → H.scale.code ((2*j.val+w)*((g+3)*E)+(S+B+B*E))
instance finite (B w S : ℕ) : Module.Finite L (Report B w S H) := by
  unfold Report
  infer_instance
theorem twice_index (g : ℕ) : 2*(∑ j : Fin g, j.val) = g*(g-1) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => j) g]
  induction g with
  | zero => simp
  | succ g ih =>
    rw [sum_range_succ,mul_add,ih,Nat.add_sub_cancel]
    cases g with
    | zero => simp
    | succ g => rw [Nat.add_sub_cancel]; ring
theorem rank (B w S : ℕ) : finrank L (Report B w S H) ≤ cost B w S E g := by
  let _ : ∀ j : Fin g, Module.Free L (H.scale.code ((2*j.val+w)*((g+3)*E)+(S+B+B*E))) :=
    fun _ => inferInstance
  rw [finrank_pi_fintype]
  refine (sum_le_sum (s := univ) fun (j : Fin g) _ =>
    H.scale.rank ((2*j.val+w)*((g+3)*E)+(S+B+B*E))).trans ?_
  have he := twice_index g
  rw [sum_add_distrib,sum_add_distrib,← sum_mul,sum_add_distrib,← mul_sum,he]
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,cost]
  exact le_of_eq (by ring)
def report (B w S h : ℕ) : box B w S h →ₗ[L] Report B w S H :=
  LinearMap.pi fun j =>
    ((H.scale.scaleAt (trajectory A f Γ) (symbol P A f Γ) j.val w B).comp
      (A.move.toLinearMap.comp (box B w S h).subtype)).codRestrict _
      fun Q => H.read Q.property j.isLt
def mark (P : Panel) (g : ℕ) : Polynomial L := top P * den P g
theorem contact {Q : box B w S h} (hq : H.report B w S h Q = 0) {y : K} (hy : y ∈ Γ)
    (hm : ¬A.hit (f y) (label y)) (hn : (mark (A.move P) g).eval (label y) ≠ 0) :
    (Polynomial.X-Polynomial.C A.α)^g ∣ sample (f y) (label y) Q.val := by
  let i : misses A f Γ := ⟨y,mem_filter.mpr ⟨hy,hm⟩⟩
  apply Sheet.remove_taylor
  rw [← moved,Polynomial.X_pow_dvd_iff]
  intro j hj
  have hh := congrFun (congrArg Subtype.val (congrFun hq ⟨j,hj⟩)) i
  change (den (A.move P) g).eval (label y) ^ (2*j+w) *
    ((top (A.move P)).eval (label y) ^ B *
      (sample (delta A (f y) (label y)) (label y) (A.move Q.val)).coeff j) = 0 at hh
  rw [mark,Polynomial.eval_mul] at hn
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left
    (pow_ne_zero _ (right_ne_zero_of_mul hn)))).resolve_left
    (pow_ne_zero _ (left_ne_zero_of_mul hn))
end Site
end Pulse
end Pressure
end Quartz71
end
end

/- QuartzDiscount -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Module
namespace Discount
variable {M N D : Type} [AddCommGroup M] [Module L M] [AddCommGroup N] [Module L N]
  [AddCommGroup D] [Module L D]
def inner (f : (M × N) →ₗ[L] D) := f.comp (LinearMap.inr L M N)
abbrev Space (f : (M × N) →ₗ[L] D) := D ⧸ LinearMap.range (inner f)
def outer (f : (M × N) →ₗ[L] D) : M →ₗ[L] Space f :=
  (LinearMap.range (inner f)).mkQ.comp (f.comp (LinearMap.inl L M N))
theorem lift {f : (M × N) →ₗ[L] D} {x : M} (hz : outer f x = 0) :
    ∃ y : N, f (x,y) = 0 := by
  change (LinearMap.range (inner f)).mkQ (f (x,0)) = 0 at hz
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at hz
  obtain ⟨y,hy⟩ := hz
  change f (0,y) = f (x,0) at hy
  exact ⟨-y,by rw [show (x,-y) = (x,0)-(0,y) by simp,map_sub,hy,sub_self]⟩
theorem rank [Module.Finite L D] (f : (M × N) →ₗ[L] D)
    (hi : ∀ y : N, f (0,y) = 0 → y = 0) :
    finrank L (Space f) + finrank L N = finrank L D := by
  have h : Function.Injective (inner f) := by
    intro y z he
    apply sub_eq_zero.mp
    apply hi
    change inner f (y-z) = 0
    rw [map_sub,he,sub_self]
  rw [← LinearMap.finrank_range_of_inj h]
  exact Submodule.finrank_quotient_add_finrank (LinearMap.range (inner f))
end Discount
end Pressure
end Quartz71
end
end

/- QuartzDiscountTrain -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Module
namespace Discount
variable {M N D : Type} [AddCommGroup M] [Module L M] [AddCommGroup N] [Module L N]
  [AddCommGroup D] [Module L D]
open Congruence
variable {P Q : Panel} {p : Scheme} {A A' : I → Frame} {q q' : I → ℕ}
  {J : Switch} {a b u w S h l : ℕ} {v : I → ℕ}
def combined (P : Panel) (p : Scheme) (v q q' : I → ℕ) (S h a u extra : ℕ) : Prop :=
  let r : Scheme := ⟨p.B,p.w,v⟩
  (S-degreeOf 3 P)*layers (p.B-4) (p.w-1) (h-ht P) +
    (S+p.B)*(p.fullFee + r.fullFee) + fee u p.w (S+p.B) a + extra <
  S*layers p.B p.w h + (S-degreeOf 3 P-p.B)*(p.subFee q + r.subFee q') +
    rebate u p.w (S-degreeOf 3 P) a
theorem with_shadow (hJ : Layout J a) (hi : Irreducible P) (hj : jdeg P = 4)
    (hv : degreeOf 1 P = 1) (hh : Exact A P q)
    (hb : Bounds p P u S h) [Module.Finite L D] [Module.Finite L N]
    (chk : box p.B p.w S h →ₗ[L] D) (hd : finrank L D ≤ l)
    (T : (box p.B p.w S h × M) →ₗ[L] N) (hiT : ∀ y, T (0,y) = 0 → y = 0)
    (hm : (S-degreeOf 3 P-p.B)*(Scheme.mk p.B p.w v).subFee q' ≤ finrank L M)
    (hn : finrank L N ≤ (S+p.B)*(Scheme.mk p.B p.w v).fullFee)
    (hc : combined P p v q q' S h a u l) :
    ∃ Q : box p.B p.w S h, ∃ y : M, ¬P ∣ Q.val ∧ trained₄ A q p P Q.val ∧
      T (Q,y) = 0 ∧ residue J P Q.val p.B u ∧ chk Q = 0 := by
  have hf : fits P p q S h a u (finrank L (Space T × D)) := by
    have hrk := Discount.rank T hiT
    unfold fits
    rw [finrank_prod]
    unfold combined at hc
    dsimp only at hc
    rw [Nat.mul_add (S+p.B),Nat.mul_add (S-degreeOf 3 P-p.B)] at hc
    omega
  obtain ⟨Q,hQ,ht,hs,hchk⟩ := Congruence.train hJ hi hj hv hh hb
    ((outer T).prod chk) hf
  obtain ⟨y,hy⟩ := lift (f := T) (x := Q) (congrArg Prod.fst hchk)
  exact ⟨Q,y,hQ,ht,hy,hs,congrArg Prod.snd hchk⟩
set_option profiler true in
set_option maxHeartbeats 1250000 in
theorem train (hJ : Layout J a) (hi : Irreducible P) (hj : jdeg P = 4)
    (hv : degreeOf 1 P = 1) (hh : Exact A P q) (hh' : Exact A' P q')
    (hb : Bounds p P u S h) [Module.Finite L D]
    (chk : box p.B p.w S h →ₗ[L] D) (hd : finrank L D ≤ l)
    (hc : combined P p v q q' S h a u l) :
    ∃ Q : box p.B p.w S h, ¬P ∣ Q.val ∧ trained₄ A q p P Q.val ∧
      trained₄ A' q' ⟨p.B,p.w,v⟩ P Q.val ∧ residue J P Q.val p.B u ∧ chk Q = 0 := by
  let r : Scheme := ⟨p.B,p.w,v⟩
  have hr : r.regular := hb.regular
  let T : (box p.B p.w S h × r.Extra P q' S) →ₗ[L] r.Report S := Scheme.gridMap hr hj.le hv.le A' q' S h
  obtain ⟨Q,y,hQ,ht,hy,hs,hchk⟩ := @with_shadow (r.Extra P q' S) (r.Report S) D inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance P p A q q' J a u S h l v
    hJ hi hj hv hh hb inferInstance inferInstance chk hd T
    (Scheme.gate_test hh' (hp := hr) (hu := hj.le) (hv := hv.le) (h := h) (S := S))
    (r.extra_rank P q' S).ge (r.report_rank S) hc
  refine ⟨Q,hQ,ht,?_,hs,hchk⟩
  intro i
  have hz := Scheme.gate_zero (hp := hr) (hu := hj.le) (hv := hv.le)
    (x := (Q,y)) (A := A') (q := q') hy i
  rw [Scheme.gate_value,trim_zero] at hz
  exact ⟨_,hz⟩
end Discount
end Pressure
end Quartz71
end
end

/- QuartzPulseGroup -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Pulse
open Axis Axis.Flank Germ
variable {P Q : Panel} {A D : Frame} {z : L} {n : ℕ}
open Module
variable {f : K → Polynomial L} {Γ : Finset K} {E B w S h j : ℕ}
variable {F : I → Frame} {v : I → ℕ} (H : ∀ i, Site P (F i) f Γ E (v i))
abbrev Reports (B w S : ℕ) := (i : I) → Site.Report B w S (H i)
instance finite (B w S : ℕ) : Module.Finite L (Reports H B w S) := by
  unfold Reports
  infer_instance
def prices (v : I → ℕ) (B w S E : ℕ) : ℕ := ∑ i, Site.cost B w S E (v i)
theorem rank (B w S : ℕ) : finrank L (Reports H B w S) ≤ prices v B w S E := by
  let _ : ∀ i : I, Module.Free L (Site.Report B w S (H i)) := fun _ => inferInstance
  rw [finrank_pi_fintype]
  exact sum_le_sum fun i _ => (H i).rank B w S
def gate (B w S h : ℕ) : box B w S h →ₗ[L] Reports H B w S :=
  LinearMap.pi fun i => (H i).report B w S h
def trained (P Q : Panel) (F : I → Frame) (f : K → Polynomial L) (Γ : Finset K)
    (v : I → ℕ) := ∀ y ∈ Γ, ∀ i, ¬(F i).hit (f y) (label y) →
    (Site.mark ((F i).move P) (v i)).eval (label y) ≠ 0 →
    (Polynomial.X-Polynomial.C (F i).α)^(v i) ∣ sample (f y) (label y) Q
theorem gate_zero {Q : box B w S h} (hq : gate H B w S h Q = 0) :
    trained P Q.val F f Γ v := fun y hy i =>
  (H i).contact (Q := Q) (congrFun hq i) hy
end Pulse
end Pressure
end Quartz71
end
end
end Twice
